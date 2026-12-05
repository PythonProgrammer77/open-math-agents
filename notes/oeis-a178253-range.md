# Every power of two greater than one occurs infinitely often in A178253

Write $w(b)$ for the number of ones in the binary expansion of $b$. An **evil** number has even weight and an **odious** number has odd weight. For an evil base $b$, let $e(b)$ be the least positive $m$ such that $b^m$ is odious, whenever such an $m$ exists. A178253 lists these exponents in increasing order of the evil bases, starting with $b=3$. [OEIS A178253](https://oeis.org/A178253)

**Theorem.** For every $q=2^r$, $r\ge 1$, there are infinitely many distinct odd evil bases $b$ with $e(b)=q$. In particular there is no uniform finite exponent bound for testing all bases. The conjecture that $e(b)$ exists for every positive evil base remains open.

## Isolating one coefficient

Fix $q$. Suppose $t$ is an odd positive integer such that $w(q!t^q)$ is odd. We first construct the bases using $t$. Set $v_0=0$ and $v_i=(q+1)^{i-1}$ for $1\le i<q$. Choose any positive integer $K$ with $2^K>q!t^q$, and put

$$b=t\sum_{i=0}^{q-1}2^{K v_i}.$$

For $1\le m\le q$, index the expansion of $b^m$ by vectors $\alpha$ of $q$ nonnegative integers with sum $m$. The block starting at bit $K\sum_i\alpha_i v_i$ has value $t^m m! / \prod_i\alpha_i!$. The block position determines $\alpha_1,\ldots,\alpha_{q-1}$ by reading its base-$(q+1)$ digits after division by $K$. The sum $m$ then determines $\alpha_0$. Each block fits into $K$ bits, so the weight of the power is the sum of the block weights.

Cyclic rotation of the coordinates leaves the multinomial coefficient unchanged. The size of every orbit divides $q$, so every orbit of size greater than one contributes an even total weight. A fixed vector has all coordinates equal. There are no such vectors for $1\le m<q$. At $m=q$, the single fixed vector is $(1,\ldots,1)$. Its block is $q!t^q$, of odd weight. Consequently $e(b)=q$. Increasing $K$ produces distinct odd bases.

## Choosing the odd multiplier

Let $D=q!$ and $C=\binom q{q/2}$. Take an even $s$ with $B=2^s>D2^q$. We show that exactly one of $t=B+1$ and $t=B-1$ makes $w(Dt^q)$ odd.

Set $A_j=D\binom qj$. The base-$B$ digits of $D(B+1)^q$ are the $A_j$. Equal digits at $j$ and $q-j$ cancel in the parity calculation, giving

$$w(D(B+1)^q)\equiv w(DC)\pmod 2.$$

For the minus sign, borrow from the next even position at each odd position in the binomial expansion. The resulting base-$B$ digits are $D$ at position zero, $B-A_j$ at odd positions, and $A_j-1$ at positive even positions. All belong to $[0,B-1]$. Now $w(B-A)=s-w(A-1)$ for $1\le A\le B$. Because $s$ is even, both kinds of nonconstant digits contribute $w(A_j-1)$ modulo two. Pairing $j$ with $q-j$ leaves the middle digit and the last digit, giving

$$w(D(B-1)^q)\equiv w(D)+w(D-1)+w(DC-1)\pmod2.$$

For $X>0$, decrementing $X$ changes its weight by $v_2(X)-1$. The two candidate parities therefore differ by $v_2(C)$ modulo two. Finally $C=2\binom{q-1}{q/2-1}$. Over the binary field, $(1+z)^q=1+z^q$. Dividing by $1+z$ shows that every coefficient of $(1+z)^{q-1}$ is one in that field. Thus $v_2(C)=1$, as needed.

## Size of the constructed bases

Choose the least admissible even $s$ and the least admissible $K$ for each $q$. Then $s=O(q\log q)$ and $K=O(q^2\log q)$. The largest exponent occurring in the sum defining $b$ is $E=K(q+1)^{q-2}$. Thus $E\le\log_2 b\le E+\log_2(qt)$. Taking logarithms gives $\log\log b=q\log q+O(\log q)$ along this family. In particular $e(b)\sim (\log\log b)/(\log\log\log b)$ for these choices as $q$ grows through the powers of two.

## Exact examples

For $q=2$, take $t=17$ and $K=10$. The base $17(1+2^{10})=17425$ has successive weights $4,9$. It has OEIS index 8713, and the published table lists $a(8713)=2$. [OEIS table](https://oeis.org/A178253/b178253.txt) For $q=4$, take $t=1023$ and $K=45$. The four successive weights of $1023(1+2^{45}+2^{225}+2^{1125})$ are $40,100,400,665$. Both were checked by powering the integers directly.

For $q=8$, taking the smallest admissible even $s$, selecting the successful sign and then taking the smallest admissible $K$ gives weights $192,864,5760,15510,57024,125036,329472,618245$. These were checked by enumerating every multinomial block.
