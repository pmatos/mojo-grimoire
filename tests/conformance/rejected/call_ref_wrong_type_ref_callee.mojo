struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

def r(ref a: M) -> ref [a] M:
    return a

def ki(var a: M) -> Int:
    return a.n

def main():
    var n = 5
    print(ki(r(n)))
