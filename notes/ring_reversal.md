# When repulsion reverses the ring rule

Derivation on paper of the law tested in `python/ring_reversal.py`. It is leading-order perturbation theory in the ring bonds and is not
formalised in Lean. The exact counterexample `ring_rule_fails` does not depend on it.

## 1. The energy that feels the twist

Cut a ring into N parts joined by weak bonds $t_1,\dots,t_N$. Every part is entered and left through one atom. A term of the
perturbation series depends on the total twist $\varphi$ only if it goes around the ring, so at lowest order it uses each bond once.
Each part then contributes only its one-electron Green function at that atom, whatever the interactions inside it:

```math
E(\varphi) = 2\cos\varphi \prod_k t_k \int_{-\infty}^{\infty}\frac{d\omega}{2\pi} \sum_{\sigma=\uparrow,\downarrow}\prod_k G_k^{\sigma}(i\omega).
```

This needs a product ground state that is not degenerate in the spin sector used.

## 2. Closed-shell parts: the usual rule at every repulsion

Let each part be alternant, half filled, with on-site repulsion and a non-degenerate singlet ground state. Particle–hole symmetry gives
$G_k(i\omega) = -i\omega \int \rho_k(\varepsilon) d\varepsilon/(\omega^2+\varepsilon^2)$ with $\rho_k \ge 0$. The product of N factors has the sign
$(-1)^{N/2}$ for even N. So $\varphi = \pi$ (Möbius) is preferred for N = 4n and $\varphi = 0$ (Hückel) for N = 4n + 2, for every
repulsion.

## 3. Centres and linkers

Take m centres (one atom, repulsion U) alternating with m linkers, each linker bonded to its own side atom with strength $\tau$. The two atom
classes differ by m atoms, so by Lieb's theorem the ground state has spin m/2 and one may take all centre spins up. With $u = U/2$ and
$z = i\omega$:

- linker: $G = z/(z^2-\tau^2)$ for both spins,
- centre: $G^{\uparrow} = 1/(z+u)$, $G^{\downarrow} = 1/(z-u)$.

Spin down at $-\omega$ equals spin up at $\omega$, and closing the contour around $z=\tau$ gives

```math
E(\varphi)=\frac{2}{\pi}\cos\varphi\prod_k t_k\;J_m,\qquad
J_m=-\frac{2\pi}{(m-1)!}\,\frac{d^{m-1}}{dz^{m-1}}\left[\frac{z}{(z+\tau)(z+u)}\right]^m_{z=\tau}.
```

| ring | $J_m$ for $\tau = 1$ | rule reversed |
|---|---|---|
| 4 | $\pi(1-u)/2(1+u)^3$ | U > 2τ |
| 6 | $3\pi(3u-1)/8(1+u)^5$ | U > 2τ/3 |
| 8 | $\pi(u^3+7u^2-29u+5)/16(1+u)^7$ | 0.361 τ < U < 5.562 τ |

## 4. At most ⌊m/2⌋ flips

Put $\omega = u x$:

```math
J_m = 2u\int_0^\infty (u^2x^2+\tau^2)^{-m}\,\frac{x^m}{(1+x^2)^{m/2}}\,\cos\!\big(m(\tfrac{\pi}{2}+\arctan x)\big)\,dx .
```

The cosine changes sign ⌊m/2⌋ times on $x>0$. Up to a positive factor the kernel is $(p+q)^{-m}$ with $p=\tau^2/u^2$ and $q=x^2$, and
$(p+q)^{-m}\propto\int_0^\infty s^{m-1}e^{-sp}e^{-sq}ds$ is sign-regular because $e^{-sp}$ is. By Karlin's
variation-diminishing theorem $J_m$ changes sign at most ⌊m/2⌋ times as U grows. Exact rational arithmetic in `flips` finds exactly
⌊m/2⌋ for m = 2, …, 22.

## 5. The two ends

- $U \to 0$: the sign of $J_m$ is $(-1)^m$, the usual rule for 2m atoms.
- $U \to \infty$, m even: the sign is $(-1)^{m/2}$, the usual rule for m atoms.
- $U \to \infty$, m odd: the leading terms of the two spins cancel. The next one has the sign $(-1)^{(m+1)/2}$, the usual rule for m + 1 atoms.

Each flip exchanges the rules of 4n and 4n + 2, so the ring behaves as if it had 2m, 2m − 2, …, m (or m + 1) atoms in turn. In the strong limit
the centre levels are full for one spin and empty for the other. The moving electrons then see a ring made of the linkers only.
