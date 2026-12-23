/-
Copyright (c) 2026 GXHI PTY LTD. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GXHI PTY LTD
-/
module

meta import GGT.Grigorchuk.WordProblem

/-!
# Regression tests for the word problem in the first Grigorchuk group

**Source.** The tests exercise `Grigorchuk.isTrivial_iff` from `GGT.Grigorchuk.WordProblem`.
-/

open Grigorchuk

set_option linter.hashCommand false
#guard isTrivial [.a, .d, .a, .d, .a, .d, .a, .d]                       -- (ad)⁴ = 1
#guard !isTrivial [.a, .d, .a, .d]                                     -- (ad)² ≠ 1
#guard isTrivial (List.flatten (List.replicate 8 [.a, .c]))            -- (ac)⁸ = 1
#guard !isTrivial (List.flatten (List.replicate 4 [.a, .c]))           -- (ac)⁴ ≠ 1
#guard isTrivial (List.flatten (List.replicate 16 [.a, .b]))           -- (ab)¹⁶ = 1
#guard !isTrivial (List.flatten (List.replicate 8 [.a, .b]))           -- (ab)⁸ ≠ 1
#guard isTrivial [.b, .c, .d]                                          -- bcd = 1
