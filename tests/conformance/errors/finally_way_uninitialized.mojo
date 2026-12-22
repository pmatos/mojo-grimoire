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


def f(k: Int) -> Int:
    var a = W(1)
    try:
        if k == 1:
            eat(a^)
            return 5
    finally:
        use(a)
    return 6


def main():
    print(f(0))
