@fieldwise_init
struct C(Copyable):
    var x: Int
def g(var a: C, b: Int) -> Int:
    print("g", a.x, b)
    return b
def main():
    var c = C(1)
    print(g(c^, c.x))
