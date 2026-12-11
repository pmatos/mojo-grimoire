struct S:
    var arr: Array[Int, 2]
    var idx: Array[Int, 1]
    def __init__(out self):
        self.arr = [5, 6]
        self.idx = [1]
def main():
    var s = S()
    print(s.arr.unsafe_get(s.idx[0]))
