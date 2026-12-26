import GraphSearch
open TriangleSearch
#print TriangleSearch.Solution
#print TriangleSearch.triangles
#check TriangleSearch.construct
#check TriangleSearch.impossible
#print axioms TriangleSearch.mem_edges
#print axioms TriangleSearch.correct
#print axioms TriangleSearch.construct
#print axioms TriangleSearch.impossible

#eval solve 0 (fun _ : Fin 0 => 0)
#eval solve 5 ![2, 2, 1, 1]
#eval solve 4 ![1, 1, 1, 0]
#eval solve 3 ![1, 0, 0, 0]
#eval solve 6 ![1, 1, 1, 1, 1, 1]
