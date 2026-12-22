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


def mt(n: Int) -> List[T]:
    print("mt", n)
    var l = List[T]()
    l.append(T(n))
    l.append(T(n + 1))
    l.append(T(n + 2))
    print("made")
    return l^


def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    try:
        print(len(mt(1)[bad(1):]))
    except e:
        print("caught")
    print("end")
