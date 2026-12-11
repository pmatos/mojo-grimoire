def main():
    var x: List[Int] = [1]
    var a = [x^]
    var c = a^.concat([[], [2]])
    print(len(c), len(c[1]), len(c[2]))
