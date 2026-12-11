struct P(Copyable):
    var x: Int
    def __init__(out self, x: Int):
        self.x = x
def main():
    var a = [P(1), P(2)]
    ref r = a.__getitem__(1)
    r.x = 5
    print(a[1].x)
