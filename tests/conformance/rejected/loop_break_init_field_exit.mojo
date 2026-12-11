struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

struct S:
    var n: Int
    def __init__(out self):
        var i = 0
        while i < 3:
            i += 1
            self.n = i
            break

def main():
    var s = S()
    print(s.n)
