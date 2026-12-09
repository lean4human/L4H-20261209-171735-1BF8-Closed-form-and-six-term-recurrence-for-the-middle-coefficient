# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Closed form and six-term recurrence for the middle coefficient of the squared row polynomial of A027170

## Original statement

    For integers $0\le k\le n$ let $T(n,k)=\binom{n+2}{k+1}+\binom{n+1}{k}+\binom{n+1}{k+1}+\binom nk-4$ (OEIS A027170), let $g_n(x)=\sum_{k=0}^n T(n,k)x^k$ and $a_n=[x^n]\,g_n(x)^2$ (A027182). Then for every $n\ge0$, $a_n=4\binom{2n+4}{n+2}+4\binom{2n+2}{n+1}+\binom{2n}{n}-72\cdot2^n+16n+40$, and for every $n\ge6$, $0=2(n+2)a_n-(17n+23)a_{n-1}+(47n+36)a_{n-2}-2(22n+17)a_{n-3}+4(20-n)a_{n-4}+8(2n-9)a_{n-5}+24(12n-47)$.

## Source or original work

    Mathesis: mathar-a027182-closed-form, version 4.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23884889-proof-of-mathar-s-conjecture-on-oeis-a027182-a-closed-form-and-the-six-term/blob/fbfa09a7d27d3985e1f5a120da1b32a27f090122/versions/v4/manuscript/note.tex
    Statement location: quote_1: bytes 2326..2418 sha256 797bad4dda4cb4cb48f1a8c3ba5469df5683f138ec042a27f93ac62b5188a7fb; quote_2: bytes 2592..2979 sha256 c126bff2a3803eb30fe6aabdacbe4e368adbc94753fc3fed6352660f12d0b60b
    Mathesis target: mathesis-papers/10.5281-zenodo.23884889-proof-of-mathar-s-conjecture-on-oeis-a027182-a-closed-form-and-the-six-term/direct-4606da4f04efad8cce39d4d9
    Source SHA-256: 071324e2c1fef96061cfcad3fbd55de90938c8fd9f871643fc288530b64db1ec
    Target SHA-256: 9f0d89a64a8d12611cdc1105cdd5c1026c0ca85e876e92f6d1d36fe7a6dc74ea
    Public package SHA-256: b2e37c6263fccb3c1fe4ce2d314a5c42e71daa481b5d6c484aa3066ee03a93d2

## Definitions and assumptions

    definitions: For integers $n\ge0$, $0\le k\le n$: $t(n,k)=\binom{n+2}{k+1}+\binom{n+1}{k}+\binom{n+1}{k+1}+\binom nk$ and $T(n,k)=t(n,k)-t(0,0)+1=t(n,k)-4$ (A027170). Row polynomial $g_n(x)=\sum_{k=0}^n T(n,k)x^k$, and $a_n=[x^n]g_n(x)^2$ (A027182, with the extension $a_0=1$).
    
    domains: $n$ ranges over nonnegative integers; values $a_n$ are integers; binomial coefficients are the usual ones on naturals.
    
    quantifiers: (i) For all $n\ge0$: closed form. (ii) For all $n\ge6$: six-term recurrence relating $a_n,\dots,a_{n-5}$.
    
    assumptions: None besides $n\ge0$ for the closed form and $n\ge6$ for the recurrence.
    
    boundaries: Closed form includes $n=0$ ($a_0=1$). The recurrence is stated for $n\ge6$ (the paper remarks it also holds at $n=5$ with $a_0=1$, but the target keeps the stated range $n\ge6$).
    
    nonvacuity: Statements are universal over all naturals (resp. $n\ge6$), so not vacuous; initial values $(a_0,\dots,a_4)=(1,18,150,820,3726)$ match the OEIS terms.
    
    prerequisites: Pascal's identity, row symmetry $T(n,k)=T(n,n-k)$, Vandermonde's convolution, binomial theorem, the recurrence $(m+1)c_{m+1}=2(2m+1)c_m$ for central binomials.
