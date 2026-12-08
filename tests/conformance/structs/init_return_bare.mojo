struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        return

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var s = S(1)
    print(s.n)
