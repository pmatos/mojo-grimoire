@fieldwise_init
struct C(Copyable):
    var x: Int
def g(a: C) -> Int:
    return a.x
def main():
    var c = C(1)
    print(g(c^))
    print(c.x)
