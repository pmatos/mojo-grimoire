def never_taken() -> Bool:
    return False


struct T(ImplicitlyCopyable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del T", self.n)
    def __add__(self, o: T) -> T:
        print("add")
        return T(self.n + o.n)
    def __bool__(self) -> Bool:
        print("bool", self.n)
        return self.n > 0


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def main():
    var i = 0
    while i < 2:
        if never_taken(): continue
        var _ = mk(i)
        print("body", i)
        i += 1
    if i == 2:
        var _ = mk(9)
    print("end")
