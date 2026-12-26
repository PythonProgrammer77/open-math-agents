"""Check the paper against the original (unfactored) linear system."""
def rank(rows, p):
    basis = {}
    for row in rows:
        for j, x in enumerate(row):
            x %= p
            if x:
                if j not in basis:
                    basis[j] = [a * pow(x, -1, p) % p for a in row]
                    break
                for i in range(j, len(row)):
                    row[i] -= x * basis[j][i]
    return len(basis)

def check(p):
    sets = [{i for i in range(p) if mask >> i & 1} for mask in range(1 << p)]
    count = 0
    for d in range(13):
        for S in sets:
            for T in sets:
                rows = [[x**j for j in range(d+1)] for x in S]
                rows += [[0]+[j*x**(j-1) for j in range(1,d+1)] for x in T]
                k = d + 1 - rank(rows, p)
                N = max(0, d + 1 - len(S) - len(S & T))
                b = len(T-S)
                assert max(0, N-b) <= k <= N-min(b,N//2)
                if p >= N:
                    assert k*(N-k) >= b*(k-1)
                if p == 2 and len(S) <= d//2+1:
                    assert k == d//2+1-len(S)+max(0,(d+1)//2-len(T))
                count += 1
    return count

if __name__ == "__main__":
    print(sum(check(p) for p in (2,3,5)), "systems passed")
