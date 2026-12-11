struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

def f(mut x: D):
    var i = 0
    while i < 3:
        i += 1
        take(x^)
        x = D(2)
        break

def main():
    var d = D(1)
    f(d)
    print(d.n)
