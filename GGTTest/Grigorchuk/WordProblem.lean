/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Grigorchuk.WordProblem

/-!
# Regression tests for the word problem in the first Grigorchuk group

**Source.** The [correctness theorem](../../GGT/Grigorchuk/WordProblem.lean#L399)
`Grigorchuk.isTrivial_iff` relates the Boolean test to equality with the identity.
-/

open Grigorchuk

set_option linter.hashCommand false
#guard isTrivial []
#guard !isTrivial [.a] && !isTrivial [.b] && !isTrivial [.c] && !isTrivial [.d]
#guard isTrivial [.a, .a] && !isTrivial [.b, .c]                        -- reduces to [] or [d]
#guard !isTrivial [.a, .b]                                             -- root swap
#guard isTrivial [.a, .d, .a, .d, .a, .d, .a, .d]                       -- (ad)⁴ = 1
#guard !isTrivial [.a, .d, .a, .d]                                     -- (ad)² ≠ 1
#guard isTrivial (List.flatten (List.replicate 8 [.a, .c]))            -- (ac)⁸ = 1
#guard !isTrivial (List.flatten (List.replicate 4 [.a, .c]))           -- (ac)⁴ ≠ 1
#guard isTrivial (List.flatten (List.replicate 16 [.a, .b]))           -- (ab)¹⁶ = 1
#guard !isTrivial (List.flatten (List.replicate 8 [.a, .b]))           -- (ab)⁸ ≠ 1
#guard isTrivial [.b, .c, .d]                                          -- bcd = 1
