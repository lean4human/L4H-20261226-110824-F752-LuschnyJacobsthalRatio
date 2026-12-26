# Limit of consecutive term ratios in Luschny’s scaled Jacobsthal sequence

## Original statement

For Luschny’s scaled Jacobsthal sequence, the ratio of each term to its successor has the limit $$\lim_{n\to\infty}\frac{a(n)}{a(n+1)}=\frac{2}{\sqrt{41}+3}=\frac{\sqrt{41}-3}{16}.$$

## Source or original work

Peter Luschny stated the ratio limit in the initial entry. His related triangle supplies the polynomial convention.

## Definitions and assumptions

Set $a(0)=1$, $a(1)=3$ and $a(2)=9$. For every integer $n\ge3$ set $a(n)=3a(n-1)+8a(n-2)$. This is $2^nJ(n,1/2)$ in the convention of A322942, where $J(n,x)=(1+x)^n$ for $0\le n\le2$ and $J(n,x)=(1+x)J(n-1,x)+2J(n-2,x)$ for $n\ge3$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Peter Luschny on squarefree values at prime indices in a scaled Jacobsthal sequence

https://raw.githubusercontent.com/oeis/oeisdata/faa633fea89877e0ae9f325dad0f9609bc33431e/seq/A323/A323232.seq

Paper 6b2f6302fe0c2a492ddaa97a / 3 / root

SHA-256: 18757b798d1f27f7ae89bd84257314ebe034c2ee206a980575fc3fd41bbe51a3

Peter Luschny, OEIS A323232, revision sixteen, line 17, the limit of the ratio of consecutive terms and the two expressions for it.

%F A323232 a(n)/a(n+1) -> 2/(sqrt(41) + 3) = (sqrt(41) - 3)/16 for n -> oo.
