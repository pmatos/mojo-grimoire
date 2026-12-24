struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
        print("make", n)
    def __enter__(self) -> Int:
        print("enter")
        return self.n
    def __exit__(self):
        print("exit")
def main():
    with M([x * 2 for x in range(3)][2]) as k:
        print([i + k for i in range(k)])
        var ys = [i for i in range(k) if i % 2 == 0]
        print(len(ys))
    var xs = [1, 2]
    with M(len([y for y in xs if y > 1])):
        print([[a, b] for a in xs for b in xs if a < b])
    for i in [j + 1 for j in range(2)]:
        with M(i) as m:
            print([m * z for z in xs])
