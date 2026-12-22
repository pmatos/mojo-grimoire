struct I(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __index__(self) -> Int:
        return self.n

def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs[I(1):])
