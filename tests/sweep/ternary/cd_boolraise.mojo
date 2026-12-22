struct B:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __bool__(self) raises -> Bool:
        raise Error("b")


def main():
    try:
        print(1 if B(1) else 2)
    except x:
        print("caught", x)
