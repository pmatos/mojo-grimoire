struct Point(Copyable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

def main():
    var p = Point(1)
    var q = p.copy(2)
    print(q.x)
