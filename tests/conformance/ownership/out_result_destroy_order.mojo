struct S:
    var x: Int
    def __init__(out self, x: Int):
        self.x = x
    def __deinit__(deinit self):
        print(self.x)

def make(x: Int) -> S:
    print(-100 - x)
    return S(x)

def mk(out r: S):
    r = S(1)
    return make(2)

def main():
    var s = mk()
    print(s.x)
