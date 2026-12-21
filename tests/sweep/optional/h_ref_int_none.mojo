def main():
    var o: Optional[Int] = 1
    ref r = o.value()
    o = 2
    print(r)
