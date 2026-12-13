def main():
    var l: List[Int] = [1]
    ref r = l^
    r[0] = 9
    print(l[0])
