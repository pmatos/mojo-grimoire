struct A(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

struct B(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

def mu(mut a: A):
    a.n += 1

def main():
    var b = B(1)
    mu(b)
    print(b.n)
