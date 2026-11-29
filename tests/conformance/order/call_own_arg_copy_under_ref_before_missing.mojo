struct T(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __bool__(self) -> Int:
        return self.n

    def me(ref self) -> ref [self] T:
        return self

def idT(var x: T) -> T:
    return x^

def pick(ref b: T) -> ref [b] T:
    return b

def main():
    var t1 = 0
    var lT: List[T] = [T(2)]
    var r = pick((idT(lT[0].me()) or t1)) or h.t
