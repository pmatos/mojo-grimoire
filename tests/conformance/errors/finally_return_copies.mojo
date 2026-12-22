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


def read() -> W:
    var a = W(1)
    try:
        return a
    finally:
        use(a)


def replaced() -> W:
    var a = W(2)
    try:
        return a
    finally:
        a = W(3)
        use(a)


def unused() -> W:
    var a = W(4)
    try:
        return a
    finally:
        print("cleanup")


def main():
    use(read())
    use(replaced())
    use(unused())
