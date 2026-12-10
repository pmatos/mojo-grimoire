struct A(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

struct B(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

def id(mut a: B) -> ref [a] B:
    return a

def r(ref a: A) -> Int:
    return a.n

def main():
    var b = B(1)
    print(r(id(b)))
