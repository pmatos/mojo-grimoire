@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

def eat(mut j: Int, var t: T):
    j += 1
    print("eat", j, t.n)

def main():
    var xs: List[Int] = [5, 6]
    var u = T(1)
    eat(xs[u.n][0], u)
    print(xs[1])
    var n = 5
    var w = T(0)
    eat(n[0][w.n], w)
    print(n)
