@fieldwise_init
struct S:
    var n: Int

    def __bool__(self) -> Int:
        return self.n

    def __invert__(self) -> Bool:
        return self.n == 4

def main():
    var s = S(4)
    print(~s, not s, (not s) and ~s, (~s) or (not s))
