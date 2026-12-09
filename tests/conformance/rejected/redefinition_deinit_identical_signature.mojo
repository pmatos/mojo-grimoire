struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def __deinit__(deinit self):
        print(1)

    def __deinit__(deinit self):
        print(2)


def main():
    var s = S()
    print(s.v)
