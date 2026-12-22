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


def f(k: Int) -> Int:
    var a = W(1)
    var b = W(2)
    for i in range(3):
        try:
            try:
                if i == k:
                    return i
                if i + k == 4:
                    continue
                if i + k == 10:
                    break
                print("body", i)
            finally:
                print("inner", i)
                use(a)
        finally:
            print("outer", i)
    use(b)
    return -1


def main():
    print(f(1))
    print(f(3))
    print(f(9))
