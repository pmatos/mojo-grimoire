struct S(Movable):
    var a: Int
    def __init__(out self):
        self.a = 0
    def __getitem__(self, i: Int) -> Int:
        return self.a
    def __setitem__(mut self, i: Int, v: Int):
        self.a = v

def inc(mut a: Int, b: Int):
    a += b

def run(s: S, n: Int):
    inc(n[0], "x")

def main():
    var s = S()
    run(s, 1)
