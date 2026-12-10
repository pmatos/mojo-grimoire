struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("init", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def first(a: T, b: T) -> T:
    print("first", a.n, b.n)
    return a


def lfirst(l: List[T], b: T) -> T:
    print("lfirst", l[0].n, b.n)
    return T(l[0].n + b.n)



def main():
    var l: List[T] = [T(1), T(2)]
    var b = T(5)
    ref r = l[0]
    r = lfirst(l, b)
    print("l", l[0].n)
    print("end")
