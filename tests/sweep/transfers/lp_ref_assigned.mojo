def main():
    var xs: List[Int] = [1, 2]
    for ref x in xs:
        ref r = xs[1]
        x = 5
        print(r)
    print("end")
