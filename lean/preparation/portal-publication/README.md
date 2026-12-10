# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Singular levels of the rational quintic Benenti system

## Original statement

    Determine exactly which level values $(h,f)\in\mathbb R^2$ yield a singular joint level of $(H,F)$ in the real-spectrum region. A joint level is singular there if it contains a point in that region where $d(H,F)$ has rank less than $2$.
    
    Prove the classification that the joint level is singular there if and only if the separation polynomial
    $$P_{h,f}(\lambda)=\lambda^2h-\lambda f-c(\lambda)$$
    has a multiple real root, meaning that some $r\in\mathbb R$ satisfies $P_{h,f}(r)=P'_{h,f}(r)=0$.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, Vladimir S. Matveev, Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry, arXiv:2611.39065v1 (2026). Section 4.3, real case, Problem 14, first sentence, PDF page 32.

## Definitions and assumptions

    Take $N=2$, $n=1$, $d=1$ and $m(\lambda)=\lambda$. Let $c\in\mathbb R[\lambda]$ be monic of degree $5$ with five distinct real roots and $c(0)>0$. Use the companion phase coordinates $(w,z,p_1,p_2)$, with $p_1,p_2$ conjugate to $w,z$. Define the potential coefficients $g_1,g_2$ and the momentum map by
    $$M=\begin{pmatrix}-w&1\\-z&0\end{pmatrix},\qquad c(M)M^{-1}=g_1M+g_2I,$$
    $$\begin{aligned}
    H&=\tfrac12(2p_1p_2+wp_2^2)+g_1,\\
    F&=\tfrac12(-p_1^2-2wp_1p_2+(z-w^2)p_2^2)-g_2.
    \end{aligned}$$
    Here $I$ is the identity. The real-spectrum region has $w^2-4z\ge 0$ and $z\ne 0$. The differential is taken in the ambient smooth phase space $z\ne 0$, also at points on the spectral diagonal $w^2-4z=0$.
