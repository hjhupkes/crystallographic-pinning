import Lake
open Lake DSL

package crystallographicPinning

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "9d581dfff2e41de989072ea63abf3daf69311520"

lean_lib Crystal where
  globs := #[`Crystal.+]

lean_lib Definitions

@[default_target]
lean_lib Results
