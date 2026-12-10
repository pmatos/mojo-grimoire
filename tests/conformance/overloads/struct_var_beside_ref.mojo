struct S(Copyable):
    var v: Int
    def __init__(out self):
        self.v = 0
def f(var s: S) -> Int:
    return 1
def f(ref s: S) -> Int:
    return 2
def main():
    var a = S()
    print(f(S()), f(a))
