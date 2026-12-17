@fieldwise_init
struct Q(ImplicitlyCopyable, RegisterPassable):
    var n: Int

@fieldwise_init
struct P(Movable):
    var a: Q

def main():
    var q = Q(1)
    var p = P(q^)
    print(p.a.n, q.n)
