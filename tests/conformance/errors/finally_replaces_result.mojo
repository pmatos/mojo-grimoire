struct W(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises:
    print("bad")
    raise Error("bad")


def always() -> W:
    try:
        return W(1)
    finally:
        print("cleanup")
        return W(2)


def sometimes(k: Int) -> W:
    try:
        return W(3)
    finally:
        print("cleanup")
        if k == 1:
            return W(4)


def raising() raises -> W:
    var a = W(5)
    try:
        return W(6)
    finally:
        bad()
        use(a)


def main():
    use(always())
    use(sometimes(0))
    use(sometimes(1))
    try:
        use(raising())
    except e:
        print("caught", e)
