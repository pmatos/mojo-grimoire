struct S:
    var arr: Array[Int, 2]
    def __init__(out self):
        self.arr = [1, 0]
    def get(mut self) -> Int:
        return self.arr.unsafe_get(self.arr[0])
def main():
    var s = S()
    print(s.get())
