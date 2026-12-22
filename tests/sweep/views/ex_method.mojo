struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def m(self, a: Span[Int, _]):
        print(len(a))

    def mm(mut self, a: Span[Int, _]):
        print(len(a))

def main():
    var k = K()
    k.m(k.l[1:])
