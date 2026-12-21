def main():
    var o: Optional[Int] = 1
    ref r = o.value()
    r = 5
    print(o)
