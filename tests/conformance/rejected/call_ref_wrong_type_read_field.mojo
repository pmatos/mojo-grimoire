struct A(Movable):
    var n: Bool

    def __init__(out self, n: Bool):
        self.n = n

def r(ref a: Int) -> Int:
    return a

def g(b: A) -> Int:
    return r(b.n)

def main():
    print(g(A(True)))
