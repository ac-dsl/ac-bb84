/-
# BB84's classical post-processing (re-exported from `ac-qkd`)

Re-exports the protocol-agnostic QKD hashing, sifting, and message/finishing primitives from
`ACQKD.Hashing`, `ACQKD.Sifting`, and `ACQKD.Messages`.
-/
import ACQKD.Hashing
import ACQKD.Sifting
import ACQKD.Messages

namespace ACBB84

export ACQKD (Seed hash hash_eq_xor hash_offset_injective toZ toZ_xor toZ_and toZ_foldl
  toZ_hash toZ_injective toZ_not Kills card_kills hash_eq_iff hash_collisions hash_universal2
  bitsAddCommGroup
  TestSet testIdx keyIdx agree sift rawKey testBits sift_agree honestAbort Honest honest_on_sifted
  BobMsg AliceMsg instNonemptyAliceMsg aliceMsg aliceKey bobFinish
  honest_keys_agree honest_abort_iff)

end ACBB84
