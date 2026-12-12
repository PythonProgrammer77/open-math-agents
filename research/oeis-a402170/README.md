# Unmatched rows in the additive rectangle array

For the smallest positive value in the zero-based array of Algorithm 1, consider the vertices whose row misses that value up to column K. The shift in the official Lean statement makes this value 2. For any two unmatched vertices n,k, the greedy rule at (n,k) forces positive i<n and j<k with S(n,j)>2, S(k,i)>2 and 2+S(i,j)=S(n,j)+S(k,i). Symmetry permits using the row at k for the vertical entry. This works on the diagonal as well.

For fixed i,j with positive indices, any finite set of ordered pairs realizing this equality, with wing bounds L and R, has at most max(0,S(i,j)+3-L-R) elements. Each possible value of the first wing determines the two vertices uniquely. Summing gives the necessary covering inequality in Cover.lean for two arbitrary finite sets of unmatched vertices. Earlier project work established that one-dimensional blocking edges form partial matchings. The two-axis inequality uses the square geometry to count ordered pairs.

The unrestricted row-surjectivity conjecture remains open. Through row and column 600 there are 202 unmatched vertices and all 40,804 ordered pairs have witnesses. Only 523 pairs have a unique witness. Vertices 500 and 547 require a northwest entry at least 21,037 in the original zero-based array. The resulting covering bound does not exclude a fixed row staying unmatched as K grows. Two independent evaluation methods agreed on the 90 by 90 square. The paper proves the first two rows and project reduction R1 proves the first four.

[Original array conjecture, §6](https://arxiv.org/abs/2503.19696) · [Project entry](https://lefttosolve.com/p/oeis-a402170)
