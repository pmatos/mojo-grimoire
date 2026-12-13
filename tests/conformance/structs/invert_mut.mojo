@fieldwise_init
struct S:
    var n: Int

    def __invert__(mut self) -> Int:
        self.n += 1
        return self.n

def main():
    var s = S(4)
    print(~s)
    print(s.n)
