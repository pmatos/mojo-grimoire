@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

def eat(mut j: Int, var t: T):
    j += 1
    print("eat", j, t.n)

def main():
    var n = 5
    var u = T(0)
    eat(n[u.n], u)
    print(n)
