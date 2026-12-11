struct D:
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del", self.n)

def take(var d: D):
    print("take", d.n)

def count(n: Int) -> Int:
    var i = 0
    var t = 0
    while i < n:
        i += 1
        if i % 2 == 0:
            continue
        t += i
        if t > 10:
            return t
    return -t

def main():
    print(count(3), count(10))
