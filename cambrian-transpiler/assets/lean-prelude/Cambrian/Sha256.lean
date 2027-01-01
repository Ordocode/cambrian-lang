-- Copyright (C) 2025-2026 The Cambrian Authors
-- SPDX-License-Identifier: GPL-3.0-only

/-!
# SHA-256 (FIPS 180-4)

A computable SHA-256 over byte lists, written from FIPS 180-4 (Secure Hash
Standard, August 2015), sections 4.1.2, 4.2.2, 5.1.1, 5.2.1, 5.3.3 and 6.2.
Emitted only for projects that set `lean.sha256: concrete`, where packed
`evm::sha256(..)` hashes its exact `abi.encodePacked` bytes with `digest`.

`digest` is `@[irreducible]`: proofs treat it as a function of its bytes and
unfold it only on purpose. No collision-resistance or injectivity statement is
made here. The message length field holds the bit length modulo `2^64`, so the
result is the standard digest for messages shorter than `2^61` bytes.
-/

namespace Cambrian.SHA256

/-- §4.2.2: the first 32 bits of the fractional parts of the cube roots of
the first 64 primes. -/
def K : Array (BitVec 32) := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- §5.3.3: the first 32 bits of the fractional parts of the square roots of
the first 8 primes. -/
def H0 : List (BitVec 32) :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-! §4.1.2: the six logical functions. -/

def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bigSigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22
def bigSigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25
def smallSigma0 (x : BitVec 32) : BitVec 32 := x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)
def smallSigma1 (x : BitVec 32) : BitVec 32 := x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

/-- `n` big-endian bytes of `v` modulo `2^(8 n)`. -/
def bytesBE (n v : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 (v / 2 ^ (8 * (n - 1 - i)))

/-- §5.1.1: append `0x80`, then zero bytes up to 56 mod 64, then the bit
length as a 64-bit big-endian integer. -/
def pad (msg : List (BitVec 8)) : List (BitVec 8) :=
  msg ++ [0x80] ++ List.replicate ((119 - msg.length % 64) % 64) 0 ++ bytesBE 8 (8 * msg.length)

/-- §5.2.1: word `i` of a 64-byte block, big-endian. -/
def word (block : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ((List.range 4).foldl (fun acc j => acc * 256 + (block.getD (4 * i + j) 0).toNat) 0)

/-- §6.2.2 step 1: the message schedule `W₀ … W₆₃`. -/
def schedule (block : List (BitVec 8)) : Array (BitVec 32) :=
  (List.range 48).foldl
    (fun w i =>
      let t := i + 16
      w.push (smallSigma1 w[t - 2]! + w[t - 7]! + smallSigma0 w[t - 15]! + w[t - 16]!))
    ((List.range 16).map (word block)).toArray

/-- The working variables `a … h`. -/
structure Vars where
  a : BitVec 32
  b : BitVec 32
  c : BitVec 32
  d : BitVec 32
  e : BitVec 32
  f : BitVec 32
  g : BitVec 32
  h : BitVec 32

def Vars.ofList (hs : List (BitVec 32)) : Vars :=
  ⟨hs.getD 0 0, hs.getD 1 0, hs.getD 2 0, hs.getD 3 0, hs.getD 4 0, hs.getD 5 0, hs.getD 6 0, hs.getD 7 0⟩

def Vars.toList (v : Vars) : List (BitVec 32) := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- §6.2.2 step 3: round `t`. -/
def round (w : Array (BitVec 32)) (v : Vars) (t : Nat) : Vars :=
  let t1 := v.h + bigSigma1 v.e + ch v.e v.f v.g + K[t]! + w[t]!
  let t2 := bigSigma0 v.a + maj v.a v.b v.c
  ⟨t1 + t2, v.a, v.b, v.c, v.d + t1, v.e, v.f, v.g⟩

/-- §6.2.2: one block folded into the hash value. -/
def compress (hs : List (BitVec 32)) (block : List (BitVec 8)) : List (BitVec 32) :=
  let w := schedule block
  let v := (List.range 64).foldl (round w) (Vars.ofList hs)
  List.zipWith (· + ·) hs v.toList

/-- §6.2: the 256-bit digest of `msg`, the eight hash words big-endian. -/
@[irreducible] def digest (msg : List (BitVec 8)) : BitVec 256 :=
  let padded := pad msg
  let hs := (List.range (padded.length / 64)).foldl
    (fun hs i => compress hs ((padded.drop (64 * i)).take 64)) H0
  BitVec.ofNat 256 (hs.foldl (fun acc x => acc * 2 ^ 32 + x.toNat) 0)

end Cambrian.SHA256
