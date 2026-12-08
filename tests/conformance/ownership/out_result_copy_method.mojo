struct S:
    var x: Int
    def __init__(out self, x: Int):
        self.x = x
    def copy(self) -> S:
        print("copy", self.x)
        return S(self.x)
    def __deinit__(deinit self):
        print(self.x)

def mk(out r: S):
    r = S(1)
    return r.copy()

def main():
    var s = mk()
    print(s.x)
