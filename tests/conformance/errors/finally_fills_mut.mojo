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


def eat(var w: W):
    print("eat", w.n)


def f(mut w: W) -> Int:
    try:
        eat(w^)
        return 5
    finally:
        w = W(3)


def main():
    var w = W(1)
    print(f(w))
    use(w)
