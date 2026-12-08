@fieldwise_init
struct C(Copyable):
    var x: Int
def g(var a: C, b: C) -> Int:
    return a.x + b.x
def main():
    var c = C(1)
    print(g(c^, c))
