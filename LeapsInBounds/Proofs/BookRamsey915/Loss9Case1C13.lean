module
public import LeapsInBounds.Proofs.BookRamsey915.Loss9Block1

@[expose] public section
namespace LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C13
open BookGraph.Cert BookGraph.Cert.Round Columns Bernstein

set_option maxHeartbeats 140000000
set_option maxRecDepth 8192

theorem swept : sweep 9 1 13 Loss9Block1.rejects = true := by
  rw [sweep,Bool.or_eq_true]
  right
  apply split0
  apply split1; apply split0
  · apply split1; apply split0
    · apply split1; apply split0
      · apply split0
        apply split4; apply split3; apply split2; apply split1; apply split0
        · apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
          · apply split6; apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
            · apply split7; apply split6; apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
              all_goals decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
          · apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
            all_goals decide +kernel
          · decide +kernel
          · decide +kernel
          · decide +kernel
          · decide +kernel
        · apply split3; apply split2; apply split1; apply split0
          all_goals decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · apply split0
        apply split3; apply split2; apply split1; apply split0
        · apply split4; apply split3; apply split2; apply split1; apply split0
          · apply split6; apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
            · apply split7; apply split6; apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
              all_goals decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
            · decide +kernel
          · decide +kernel
          · decide +kernel
          · decide +kernel
          · decide +kernel
        · apply split3; apply split2; apply split1; apply split0
          all_goals decide +kernel
        · decide +kernel
        · decide +kernel
    · apply split0
      apply split0
      apply split3; apply split2; apply split1; apply split0
      · apply split4; apply split3; apply split2; apply split1; apply split0
        · apply split6; apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
          all_goals decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
  · apply split0
    apply split0
    apply split0
    apply split3; apply split2; apply split1; apply split0
    · apply split4; apply split3; apply split2; apply split1; apply split0
      · apply split5; apply split4; apply split3; apply split2; apply split1; apply split0
        all_goals decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

end LeapsInBounds.Proofs.BookRamsey915.Loss9Case1C13
