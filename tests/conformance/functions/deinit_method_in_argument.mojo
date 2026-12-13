struct T(Movable):
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def take(deinit self) -> Int:
        return self.v
    def __deinit__(deinit self):
        print("del", self.v)

def inc(x: Int) -> Int:
    return x + 1

def main():
    var g = inc
    var t = T(5)
    print(g(t^.take()))
    print("end")
