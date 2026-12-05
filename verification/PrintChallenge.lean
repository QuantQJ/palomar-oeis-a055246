module

import Challenge

/-! Prints, fully elaborated, the definitions and the type of the theorem of `Challenge.lean`.
Run: `lake env lean verification/PrintChallenge.lean`. The two printouts are compared in
`verification/README.md`. -/

set_option pp.all true
#print OeisA055246.cantorKept
#print OeisA055246.cantorErased
#print OeisA055246.a055246
#check @OeisA055246.jeffery_pow
