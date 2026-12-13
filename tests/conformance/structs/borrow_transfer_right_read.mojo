@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int
    var f: Bool

    def __bool__(self) -> Bool:
        print("boolT", self.n)
        return self.f

    def __deinit__(deinit self):
        print("delT", self.n)


def t(k: Int) -> Bool:
    print("t", k)
    return True


def ret_b(var x: T) -> Bool:
    return (t(0) and x^) or x.f


def main():
    print(ret_b(T(1, False)))
