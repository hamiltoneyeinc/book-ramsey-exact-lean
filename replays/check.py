#!/usr/bin/env python3
import json
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import perf_counter

REPO = Path(__file__).resolve().parents[1]
REQUEST = Path("replays/book-ramsey-9-15.json")
CHECKER = Path("scripts/check_lean.lean")
CHECKER_SHA256 = "671b5b0594e0d254be960607d185eff8048f878e5aa616d1b549fec0649978dd"
COMMAND = ["lake", "env", "lean", "--run", str(CHECKER), str(REQUEST)]
PROOF = "LeapsInBounds.Proofs.BookRamsey915."
TRUSTED = "LeapsInBounds.Statements.BookRamsey"
UPPER = "LeapsInBounds.BookRamsey.UpperBound"
MATCH = PROOF + "StatementMatch"
CONTROLS = {
    "upper": (TRUSTED, UPPER, PROOF + "Bound", PROOF + "upper"),
    "mathlib": (TRUSTED, UPPER, PROOF + "MathlibUpper", PROOF + "upper49_mathlib"),
    "statement-match": (MATCH, MATCH + ".statementMatch", MATCH, MATCH + ".statement"),
}


def json_object(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return result


def validate_request(request):
    expected = [
        {
            "id": f"{label}-{size}",
            "statementModule": statement_module,
            "statement": statement,
            "args": [9, 15, size],
            "proofModule": proof_module,
            "theorem": theorem,
        }
        for size in (49, 48)
        for label, (statement_module, statement, proof_module, theorem) in CONTROLS.items()
    ]
    if request != expected:
        raise ValueError("Replay request differs from the six expected controls")


def validate_output(output):
    errors = json.loads(output, object_pairs_hook=json_object)
    if not isinstance(errors, dict):
        raise ValueError("Checker output must be a JSON object")
    negative_ids = {f"{label}-48" for label in CONTROLS}
    positive_errors = {key: value for key, value in errors.items() if key not in negative_ids}
    if positive_errors != {} or set(errors) != negative_ids:
        raise ValueError("Expected no positive errors and exactly three negative errors")

    args = " ".join(f"(OfNat.ofNat.{{0}} Nat {n} (instOfNatNat {n}))" for n in (9, 15, 48))
    for label, (_, statement, _, theorem) in CONTROLS.items():
        message = errors[f"{label}-48"]
        expected = f"`{statement} {args}`"
        pattern = rf"{re.escape(theorem)} has type `[^`]+`, not {re.escape(expected)}"
        if not isinstance(message, str) or not re.fullmatch(pattern, message):
            raise ValueError(f"{label}-48 did not produce the expected type mismatch")
    return errors


def main():
    request_bytes = (REPO / REQUEST).read_bytes()
    validate_request(json.loads(request_bytes, object_pairs_hook=json_object))
    if sha256((REPO / CHECKER).read_bytes()).hexdigest() != CHECKER_SHA256:
        raise ValueError("Checker does not match the pinned upstream file")

    start = perf_counter()
    run = subprocess.run(COMMAND, cwd=REPO, capture_output=True, text=True, check=True)
    seconds = round(perf_counter() - start, 3)
    errors = validate_output(run.stdout)
    result = {
        "command": COMMAND,
        "returncode": run.returncode,
        "replay_seconds": seconds,
        "checker_sha256": CHECKER_SHA256,
        "request_sha256": sha256(request_bytes).hexdigest(),
        "positive_errors": {},
        "negative_errors": errors,
        "stdout": run.stdout,
    }
    destination = REPO / REQUEST.with_name("author-result.json")
    with NamedTemporaryFile("w", dir=destination.parent, encoding="utf-8", delete=False) as out:
        temporary = Path(out.name)
        try:
            out.write(json.dumps(result, indent=2) + "\n")
            out.close()
            temporary.replace(destination)
        finally:
            temporary.unlink(missing_ok=True)
    print(f"Six replay controls passed in {seconds} seconds")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        raise SystemExit(str(error)) from error
